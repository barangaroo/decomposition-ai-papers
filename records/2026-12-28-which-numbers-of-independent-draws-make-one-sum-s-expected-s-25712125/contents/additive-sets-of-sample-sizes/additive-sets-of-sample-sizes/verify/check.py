"""Integer polynomial expansion for the shortfall example and finite blocks."""
from argparse import ArgumentParser
from math import comb

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


def product(a, b):
    out = {}
    for x, p in a.items():
        for y, q in b.items():
            out[x+y] = out.get(x+y, 0)+p*q
    return out


def value(law, s, p):
    return sum(m*(s-x)**p for x, m in law.items() if x <= s)


def compare(a, b, p):
    assert sum(a.values()) == sum(b.values()) and p in (0, 1)
    return min(value(a, s, p)-value(b, s, p) for s in a.keys() | b.keys()) >= 0


def quadratic_coeffs(law, left):
    return tuple(sum(m*comb(2, k)*(-x)**k for x, m in law.items() if x <= left)
                 for k in range(3))


def example():
    x, y = {0: 5, 2: 45}, {1: 18, 3: 32}
    a = b = {0: 1}
    for n in range(1, 6):
        a, b = product(a, x), product(b, y)
        assert compare(a, b, 0) == (n in {2, 4, 5})
        assert compare(a, b, 1) == (n > 1)
        for p, expected in enumerate(([-13, 0, -3061, 0, 0], [-8, 0, 0, 0, 0])):
            assert min(value(a, s, p)-value(b, s, p) for s in range(3*n+1)) == expected[n-1]
        if n == 3:
            assert value(a, 5, 0)-value(b, 5, 0) == -3061
    want = [(5, 0, 0), (-13, 36, -18), (32, -144, 162), (0, 48, -126)]
    for j, coef in enumerate(want):
        assert tuple(v-w for v, w in zip(quadratic_coeffs(x, j), quadratic_coeffs(y, j))) == coef
    assert (5*9+45) == 18*5 and (5*81+45) == 18*25
    print("Two-point laws: crossing, linear and quadratic tests confirmed.")


def block(G, N, mutate, mutate_tail=False):
    H = max(G)
    K = (H+1)**2
    w = (H+1)*max(H, N)+1
    T = 8*(H+2)**N
    # t=1/T, both measures multiplied by T**K.
    x = {H+1-g: T**(K-g) for g in (0, *G)}
    x[0] = x[w] = 1
    y = {0: 1, H: T**(K-1)}
    y[w] = sum(x.values())-sum(y.values())
    if mutate:
        # Move the left mass just above H to H itself, destroying the missing sum.
        x[H] = x.pop(H+1)
    if mutate_tail and G == (2,):
        # Move mass 7t^2/2 from location 3 to location 1: success at 2 survives,
        # but the left inequality in (2) must fail at n = 1.
        moved = 7*T**(K-2)//2
        x[3] -= moved
        x[1] += moved
    assert y[w] > 0 and min(x.values()) > 0
    a = b = {0: 1}
    successes = {0}
    for n in range(1, N+1):
        a, b = product(a, x), product(b, y)
        if any(n-g in successes for g in G):
            successes.add(n)
        assert compare(a, b, 0) == (n in successes), (G, n, "sum")
        if n not in successes:
            # Inequality (2) literally, in units where t = 1/T and every mass is
            # multiplied by T**K (the common normalizer B cancels): the left mass on
            # [0, nH] is at most (H+2)**n t**(n+1), the right mass at nH at least t**n.
            assert value(a, n*H, 0)*T**(n+1) <= (H+2)**n*T**(K*n), (G, n, "left tail (2)")
            assert b.get(n*H, 0)*T**n >= T**(K*n), (G, n, "right atom (2)")
    return N


def main():
    args = ArgumentParser()
    args.add_argument("--base", action="store_true")
    args.add_argument("--mutate", action="store_true")
    args.add_argument("--mutate-tail", action="store_true")
    opt = args.parse_args()
    if opt.base:
        assert compare({0: 1}, {1: 1}, 0) and compare({0: 1}, {1: 1}, 1)
        assert not compare({1: 1}, {0: 1}, 0)
        assert not compare({1: 1}, {0: 1}, 1)
        print("Ordered point masses and reversed controls confirmed.")
        return
    cases = [((2,), 9), ((3,), 8), ((2, 5), 7), ((3, 4), 7), ((2, 7), 7),
             ((4, 6), 8), ((3, 5, 7), 7)]
    assert sum(block(G, n, opt.mutate, opt.mutate_tail) for G, n in cases) == 53
    print("53 finite block orders and all omitted-size tail bounds confirmed.")
    example()


if __name__ == "__main__":
    main()
