"""Check the two commuting root actions and the order filtration over Z."""
from argparse import ArgumentParser
from collections import Counter
from math import prod
import sys

if not __debug__:
    sys.exit("Verification requires assertions. Run without -O.")


def fall(n, p):
    return prod(range(n - p + 1, n + 1))


def shift(row, k, n):
    new = list(row)
    new[k] += n
    return tuple(new)


def move(poly, i, level, mutate):
    # E_(i3) on x3^level P in the quotient by x.y.
    ans = Counter()
    for row, c in poly.items():
        ans[shift(row, i, 1)] += c * level
        if row[i + 2] and not mutate:
            reduced = shift(row, i + 2, -1)
            for j in (0, 1):
                ans[shift(shift(reduced, j, 1), j + 2, 1)] += c * row[i + 2]
    return ans


def action(f, a, reverse=False, mutate=False):
    ans = Counter()
    for (i, j, k, l), c in f.items():
        term = Counter({(0, 0, k, l): c})
        steps = [0]*i + [1]*j
        for h, direction in enumerate(steps[::-1] if reverse else steps):
            term = move(term, direction, a-h, mutate)
        ans.update(term)
    return ans


def times_pair(f):
    ans = Counter()
    for key, c in f.items():
        for i in (0, 1):
            ans[shift(shift(key, i, 1), i + 2, 1)] += c
    return ans


def order_value(f):
    # Polynomial division by L, with leading monomial x1*y1.
    # Return order and remainder upon removing the largest power.
    depth = 0
    f = Counter({k:v for k,v in f.items() if v})
    assert f
    while True:
        q, rem = Counter(), Counter()
        while f:
            u = max(f)
            c = f.pop(u)
            if not c:
                continue
            if u[0] and u[2]:
                t = shift(shift(u, 0, -1), 2, -1)
                q[t] += c
                f[shift(shift(t, 1, 1), 3, 1)] -= c
            else:
                rem[u] += c
        if rem:
            return depth, rem
        assert q
        f = q
        depth += 1


def test(base, mutate):
    count = 0
    for a in range(4 if base else 9):
        for p in range(a+1):
            for b in range(1 if base else 7):
                for depth in range(min(p,b)+1):
                    for i in range(p-depth+1):
                        for j in range(b-depth+1):
                            if i*j:
                                continue
                            f = Counter({(i,p-depth-i,j,b-depth-j):1})
                            for _ in range(depth):
                                f = times_pair(f)
                            before, rem = order_value(f)
                            assert before == depth
                            image = action(f, a, mutate=mutate)
                            assert action(f, a, reverse=True, mutate=mutate) == image
                            h, out = order_value(image)
                            coef = sum(fall(a,p-t)*fall(depth,t)*fall(p+b-depth+1,t)//fall(t,t)
                                       for t in range(depth+1))
                            assert h == depth and out == Counter({k:coef*v for k,v in rem.items()}), (
                                "contraction filtration mismatch",a,p,b,depth,i,j)
                            count += 1
    assert count >= 20
    print("all assertions held:", count, "integral basis images, order and diagonal action")


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("--base", action="store_true")
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    test(args.base, args.mutate)
