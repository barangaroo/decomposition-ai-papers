"""Independent exact check by multinomial counts, sorted ranks and integrated prefixes."""
from itertools import combinations_with_replacement
from math import factorial
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


def word_counts(rows, size):
    runs = {}
    for indices in combinations_with_replacement(range(len(rows)), size):
        position = sum(rows[i][0] for i in indices)
        count = factorial(size)
        for i in set(indices):
            k = indices.count(i)
            count = count // factorial(k) * rows[i][1]**k
        runs[position] = runs.get(position, 0) + count
    assert sum(runs.values()) == sum(m for _, m in rows)**size
    return sorted(runs.items())


def ranks(a, b, *, integrated=False):
    # Synchronously consume the two sorted lists in runs.
    x, y = list(reversed(a)), list(reversed(b))
    left = right = diff = 0
    ok = True
    while x or y or left or right:
        if left == 0:
            u, left = x.pop()
        if right == 0:
            v, right = y.pop()
        take = min(left, right)
        assert take > 0
        diff += take*(u-v)
        if (diff > 0 if integrated else u > v):
            ok = False
        left -= take
        right -= take
    return ok


def verify_table(mutate_tail=False):
    patterns = [
        ((2,), 9, [2, 4, 6, 8]),
        ((3,), 8, [3, 6]),
        ((2, 5), 7, [2, 4, 5, 6, 7]),
        ((3, 4), 7, [3, 4, 6, 7]),
        ((2, 7), 7, [2, 4, 6, 7]),
        ((4, 6), 8, [4, 6, 8]),
        ((3, 5, 7), 7, [3, 5, 6, 7])
    ]
    total = 0
    for G, N, known in patterns:
        h = max(G)
        t = Q(1, 8*(h+2)**N)
        c = t**((h+1)**2)
        end = 1+N*(h+1)
        rows = [(0, c), (end, c), (h+1, Q(1))]+[(h-g+1, t**g) for g in G]
        if mutate_tail and G == (2,):
            # Move mass 7t^2/2 from location 3 to location 1 (must violate (2) at n = 1).
            rows = [(0, c), (end, c), (h+1, 1-Q(7, 2)*t**2), (1, t**2+Q(7, 2)*t**2)]
        right = [(0, c), (h, t), (end, sum(p for x, p in rows)-c-t)]
        def integral_weights(table):
            assert all((p/c).denominator == 1 and p > 0 for x, p in table)
            return [(x, int(p/c)) for x, p in table]
        for n in range(1, N+1):
            a, b = [word_counts(integral_weights(table), n) for table in (rows, right)]
            assert ranks(a, b) == (n in known)
            if n not in known:
                # Inequality (2) literally (unnormalized masses).
                assert sum(m for x, m in a if x < n*h+1)*c**n <= (h+2)**n*t**(n+1)
                assert sum(m for x, m in b if x == n*h)*c**n >= t**n
            total += 1
    assert total == 53
    print("Sorted rank runs and multinomial weights agree at all 53 sizes.")


def example():
    for n in range(1, 6):
        a = word_counts([(0, 1), (2, 9)], n)
        b = word_counts([(1, 9), (3, 16)], n)
        u = [(x, y*5**n) for x, y in a]
        v = [(x, y*2**n) for x, y in b]
        assert ranks(u, v) == (n in (2, 4, 5))
        assert ranks(u, v, integrated=True) == (n in (2, 3, 4, 5))
        differences = dict(u)
        for x, count in v:
            differences[x] = differences.get(x, 0)-count
        area = cdf = 0
        flow, integral = [], []
        for cut in range(3*n+1):
            cdf += differences.get(cut, 0)
            flow.append(cdf)
            integral.append(area)
            area += cdf
        assert min(flow) == {1: -13, 3: -3061}.get(n, 0)
        assert min(integral) == (-8 if n == 1 else 0)
        if n == 3:
            assert sum(m for x, m in u if x <= 5)-sum(m for x, m in v if x <= 5) == -3061
    # Three values determine each difference polynomial on its interval.
    for s in (Q(j, 4) for j in range(17)):
        val = 50*(sum(max(0, s-x)**2 for x in [0]+[2]*9)/Q(10)
                  -sum(max(0, s-y)**2 for y in [1]*9+[3]*16)/Q(25))
        z = (5*s*s if s <= 1 else (5*s*s-18*(s-1)**2 if s <= 2 else
             (2*(4*s-9)**2 if s <= 3 else 48*s-126)))
        assert val == z and val >= 0
    print("Lower prefix sums and quadratic interpolation confirm the two-point example.")


if __name__ == "__main__":
    import sys
    verify_table("--mutate-tail" in sys.argv[1:])
    example()
