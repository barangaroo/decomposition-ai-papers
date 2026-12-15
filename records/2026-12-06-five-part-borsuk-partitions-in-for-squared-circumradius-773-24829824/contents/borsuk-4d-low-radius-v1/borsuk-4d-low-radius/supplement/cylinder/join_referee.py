"""Exact lifted-norm replay of the four-dimensional cylinder certificate."""
from math import isqrt
from pathlib import Path

U = 10_000_000
SQUARE = U * U
H = isqrt(SQUARE // 8)
assert H**2 < SQUARE // 8 < (H + 1)**2
TARGET = 24999 * SQUARE // 100000


def product_range(a, b, c, d):
    values = (a*c, a*d, b*c, b*d)
    return min(values), max(values)


def square_range(a, b):
    return (0 if a <= 0 <= b else min(a*a, b*b), max(a*a, b*b))


def check(q0, q1, sites):
    (a, zero_y, b, c), (zero_x, d, e, f), (zero_1, zero_2, g, j) = sites
    assert (zero_y, zero_x, zero_1, zero_2) == (0, 0, 0, 0)
    assert a > 0 and d > 0 and 0 <= q0 <= q1 <= U//4
    s_floor = isqrt(SQUARE//4 - q1*q1)
    assert s_floor > 0
    norms = [sum(t*t for t in site) for site in sites]
    # The three axes are squared norm, z, and height. Their integer endpoints
    # describe closed real intervals in units of 1/U.
    stack = [((0, 3*U//8), (-U//2, U//2), (-5*U//8, 5*U//8))]
    count = 0
    while stack:
        box = stack.pop()
        count += 1
        (n0, n1), (z0, z1), (h0, h1) = box
        hh0, hh1 = product_range(H, H+1, h0, h1)
        zmin, zmax = square_range(z0, z1)
        hmin, hmax = square_range(h0, h1)
        nl, nr = n0*U, n1*U
        if nl - hmax > SQUARE//4 or zmin+hmin > nr:
            continue
        slack = 5*SQUARE//8 - nl
        if slack + 2*hh1 < 0:  # balanced upper contacts
            continue
        # Outside a candidate ball, 2<p,site> <= n+|site|²-target.
        def allowance(v, w, norm):
            return nr + norm - TARGET - 2*(min(v*z0, v*z1) + min(w*h0, w*h1))
        if allowance(g, j, norms[2]) < 0:
            continue
        # Bounds on x from the opposite lower pole and first uncovered ball.
        xmax = min((slack-2*hh0)//U, allowance(b, c, norms[0])//(2*a))
        # Bounds on y from the farther chord endpoint and second uncovered ball.
        _, qz1 = product_range(q0, q1, z0, z1)
        ymax = min((slack+2*(qz1+hh1))//(2*s_floor), allowance(e, f, norms[1])//(2*d))
        # A negative floor implies that a nonnegative coordinate has a
        # strictly negative upper bound.
        if min(xmax, ymax) < 0:
            continue
        # Add one lattice unit before squaring to round these bounds outward.
        if (xmax+1)**2 + (ymax+1)**2 + zmax + hmax < nl:
            continue
        axis = max(range(3), key=lambda k: box[k][1] - box[k][0])
        lo, hi = box[axis]
        mid = (lo+hi)//2
        assert lo < mid < hi, (q0, q1, box)
        for half in ((lo, mid), (mid, hi)):
            stack.append(box[:axis] + (half,) + box[axis+1:])
    return count


def main():
    last = 0
    for line in Path(__file__).with_name("JOIN-CENTERS.txt").read_text().splitlines():
        q0, q1, *flat = [int(v)*(U//100000) for v in line.split()]
        assert q0 == last < q1 and len(flat) == 12
        count = check(q0, q1, [flat[k:k+4] for k in (0, 4, 8)])
        print(f"{q0/U:g} to {q1/U:g}: {count} boxes")
        last = q1
    assert last == U//4


if __name__ == "__main__":
    main()
