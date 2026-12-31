"""Verify the lower activity bound by explicit rational nonnegative combinations."""
import json
import sys
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")


def in_simplex(x, rays, simplex):
    # The last admissible index is the sum of all generators.
    extended = rays + [list(map(sum, zip(*rays)))]
    assert len(simplex) == len(x) == 6
    assert all(0 <= i <= len(rays) for i in simplex)
    basis = [extended[i] for i in simplex]
    a = [list(map(Fraction, row)) for row in zip(*basis, x)]
    for i in range(6):
        pivot = next(j for j in range(i, 6) if a[j][i])
        a[pivot], a[i] = a[i], a[pivot]
        a[i] = [c / a[i][i] for c in a[i]]
        for j in range(6):
            if i != j and a[j][i]:
                a[j] = [p - a[j][i] * q for p, q in zip(a[j], a[i])]
    w = [row[-1] for row in a]
    assert min(w) >= 0
    assert x == [sum(a * b for a, b in zip(w, col)) for col in zip(*basis)]


def join(x, y):
    b, c, e, d, f, g = x
    B, C, E, D, F, G = y
    return [b*(B+C)+c*B, c*C, e*(B+C+E)+(b+c)*E,
            d*(B+C)+b*(D+F)+f*B+c*D, f*C+c*F,
            g*(B+C+E)+e*(D+F+G)+(d+f)*E+(b+c)*G]


def extend(t, x):
    b, c, e, d, f, g = x
    p = (2 if "--mutate" in sys.argv else 3) if t == 2 else 1
    s = b + c + e
    y = [3*s, 9*b, 9*c, 3*(d+f+g)+(p-3)*s, 9*d+3*p*b, 9*f+3*p*c]
    assert 3*(y[3]+y[4]) + (2 if t == 0 else 0)*(y[0]+y[1]) >= 0
    return (2, 0, 1)[t], y


def check():
    data = json.loads(Path(__file__).with_name("tilt.json").read_text())
    rays = data["rays"]
    assert len(rays) == 3 and list(map(len, rays)) == [6, 5, 15]
    for v in rays:
        assert all(len(x) == 6 and min(x[:3]) >= 0 for x in v)
        v.extend([[0,0,0,1,-1,0], [0,0,0,0,1,-1], [0,0,0,-1,0,4]])
    certs = iter(data["cones"])
    leaf = [3,0,9,-2,0,3]
    assert 3*leaf[3] + 2*leaf[0] >= 0
    candidates = [(2, leaf)]
    if "--base" not in sys.argv:
        candidates.extend(extend(t, x) for t, row in enumerate(rays) for x in row)
    count = 0
    for t, x in candidates:
        in_simplex(x, rays[t], next(certs))
        count += 1
        for s, row in enumerate(rays):
            for y in row:
                in_simplex(join(x, y), rays[max(t, s)], next(certs))
                count += 1
    if "--base" in sys.argv:
        # The path on two vertices has two singletons and one pair.
        _, pair = extend(2, leaf)
        assert sum(pair[3:5])*21 == 4*sum(pair[:2])
        assert count == 36
    else:
        assert next(certs, None) is None and count == 1296
    print("PASS", count, "nonnegative rational combinations")


if __name__ == "__main__":
    check()
