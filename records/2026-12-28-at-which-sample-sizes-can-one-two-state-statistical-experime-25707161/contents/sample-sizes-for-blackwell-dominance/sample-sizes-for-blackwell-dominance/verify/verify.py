"""An independent multinomial calculation and a comparison of sorted prefixes."""
from math import comb
from itertools import combinations_with_replacement

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


def hist(rows, n, product=False):
    # Enumerate unordered multisets. Multiply by the number of possible orders.
    out = {}
    for word in combinations_with_replacement(range(len(rows)), n):
        v = int(product)
        mass = 1
        left = n
        for i in set(word):
            count = word.count(i)
            x, weight = rows[i]
            v = v * x**count if product else v + x*count
            mass *= comb(left, count)*weight**count
            left -= count
        out[v] = out.get(v, 0) + mass
    assert sum(out.values()) == sum(v for _, v in rows)**n
    return out


def sorted_order(left, right, *, largest=False, pointwise=False):
    # Perform a simultaneous walk on two lists compressed into runs.
    assert sum(left.values()) == sum(right.values())
    a, b = (sorted(h.items(), reverse=not largest) for h in (left, right))
    x = y = m = n = gap = 0
    ok = True
    while a or b or m or n:
        if not m:
            x, m = a.pop()
        if not n:
            y, n = b.pop()
        size = min(m, n)
        assert size > 0
        gap += (y-x)*size
        if (x > y if pointwise else gap < 0):
            ok = False
        m -= size
        n -= size
    assert pointwise or gap == 0
    return ok


def make(G, N, kind, tied):
    h = max(G)
    u = (h+1)*max(N, h)+1
    v = u*(h+1)
    base = 16*(2*N*h+1)*(h+2)**N
    L = (h+1)**2
    rows = [(h+1-g, base**(L-g)) for g in G] + [(h+1, base**L)]
    other = [(h, base**(L-1))]
    residual = sum(x for _, x in rows)-other[0][1]
    other.append((u, residual))
    if tied:
        rows.append((0, 1))
        other.append((0, 1))
    if kind == 0:
        return rows, other
    def phi(x):
        return x if kind == 1 else (1 << x)
    short = (sum(phi(x)*m for x, m in other)
             - sum(phi(x)*m for x, m in rows))
    step = phi(v)-phi(u)
    assert short > 0
    a = [(x, m*step) for x, m in rows] + [(v, short)]
    b = [(x, m*step+(short if x == u else 0)) for x, m in other]
    assert sum(phi(x)*m for x, m in a) == sum(phi(x)*m for x, m in b)
    return a, b


def sample():
    # x, y over a common denominator 90. The counts are state-zero masses in 27ths.
    x = [(8, 6), (2, 21)]
    y = [(16, 1), (4, 16), (1, 10)]
    assert [sum(a*b for a, b in z) for z in (x, y)] == [90, 90]
    ans = []
    mins = []
    for n in range(1, 8):
        l, r = hist(x, n, True), hist(y, n, True)
        assert sum(l.values()) == sum(r.values()) == 27**n
        if sorted_order(l, r, largest=True):
            ans.append(n)
        # Exact positive parts of vector entries, in scaled integer coordinates.
        def mass(z, cutoff):
            return sum(max(0, k-cutoff)*m for k, m in z.items())
        vals = []
        for d in sorted(l.keys() | r.keys())[1:-1]:
            num = (mass(r, d)-mass(l, d))*8**n
            assert num % d == 0
            vals.append(num//d)
        mins.append(min(vals))
    assert ans == [2, 4, 6, 7]
    assert mins == [-24, 192, -308736, 12288, -2670034944, 786432, 6291456]
    print("The sorted lists of 27 entries give successes at 2, 4, 6 and 7 through 7.")
    print("Interior minima", mins)


def main():
    trial = [((2,), 9, {2, 4, 6, 8}), ((2, 7), 7, {2, 4, 6, 7}),
             ((2, 3), 4, {2, 3, 4}), ((3, 4), 7, {3, 4, 6, 7}),
             ((3,), 8, {3, 6}), ((4, 6), 8, {4, 6, 8}),
             ((3, 5, 7), 7, {3, 5, 6, 7})]
    checks = 0
    for G, N, expected in trial:
        for kind in (0, 1, 2):
            for tied in (0, 1):
                a, b = make(G, N, kind, tied)
                for n in range(1, N+1):
                    left, right = hist(a, n), hist(b, n)
                    if n not in expected:
                        limit = max(G)*n
                        early = sum(z for j, z in left.items() if j <= limit)
                        assert b[0][1]**n > early*(2+4*limit)
                    if kind == 2:
                        left, right = ({1 << j: v for j, v in l.items()} for l in (left, right))
                    assert sorted_order(left, right, pointwise=not kind) == (n in expected)
                    checks += 1
    assert checks == 300
    print("Multinomial counts and sorted runs confirm all 300 comparisons and gap estimates.")
    sample()


if __name__ == "__main__":
    main()
