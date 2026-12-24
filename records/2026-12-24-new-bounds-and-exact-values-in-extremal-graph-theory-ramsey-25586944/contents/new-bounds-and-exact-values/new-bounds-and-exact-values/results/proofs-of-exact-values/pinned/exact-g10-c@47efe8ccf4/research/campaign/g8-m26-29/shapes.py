#!/usr/bin/env python3
"""Complete case list for refuting exactly E edges on (m,n), girth >= 8, when all degrees are >= 3 except
that at most r2 rows and at most c2 columns have degree 2.  Proof of completeness: README.md, Lemma 3.
Usage: shapes.py m n E [r2 c2]          prints one line per case: SHAPE SIZES

w(c) = number of rows at distance exactly 3 from column c = sum over rows a of c and further columns c' on a
of (|c'|-1).  The root is a column with w maximal and, among those, of smallest size.
A case is (shape of the root, exact sizes of the columns that do not meet it).
"""
import functools
import sys


def show(shape):
    return '/'.join(''.join("0123456789abcdefghijklmnopqrstuvwxyz"[k] for k in t) for t in shape)


def wt(shape):
    """number of rows at distance exactly 3 from the root"""
    return sum(k - 1 for t in shape for k in t)


def convex_min(total, parts):
    q, r = divmod(total, parts)
    return (parts - r) * q * (q - 1) + r * (q + 1) * q


def max_degree(M, r2, c2):
    """largest k with k + 2*2*k - 2*r2 - c2 <= M: size of a column whose radius-3 ball fits (Lemma 1)"""
    return (M + 2 * r2 + c2) // 5


def tuples(total, lo, hi, minlen, maxlen):
    """non-increasing tuples of k in [lo,hi] with sum (k-1) <= total and length in [minlen,maxlen]"""
    def rec(left, top, length):
        yield ()
        if length:
            for k in range(min(top, left + 1), lo - 1, -1):
                for r in rec(left - k + 1, k, length - 1):
                    yield (k,) + r
    return [t for t in rec(total, hi, maxlen) if len(t) >= minlen]


def shapes(M, N, r2, c2):
    """all root shapes: ball <= M, at most N columns, degrees within the limits"""
    kc, kr = max_degree(M, r2, c2), max_degree(N, c2, r2)
    out = []
    for k0 in range(2 if c2 else 3, kc + 1):
        rows = sorted(set(tuples(M - k0, 2 if c2 else 3, kc, 1 if r2 else 2, kr - 1)), reverse=True)
        w = [sum(k - 1 for k in t) for t in rows]
        if not rows:
            continue
        need = min(w)

        def rec(i, left, start, cols, acc):
            if i == k0:
                out.append(tuple(acc))
                return
            for z in range(start, len(rows)):
                t = rows[z]
                if w[z] + need * (k0 - i - 1) > left or cols + len(t) > N:
                    continue
                new = acc + [t]
                if sum(len(u) == 1 for u in new) <= r2 and \
                        sum(k == 2 for u in new for k in u) + (k0 == 2) <= c2:
                    rec(i + 1, left - w[z], z, cols + len(t), new)
        rec(0, M - k0, 0, 1, [])
    return out


@functools.lru_cache(None)
def size_types(n, e, lo, hi):
    """non-increasing sequences of n integers in [lo,hi] with sum e"""
    if n == 0:
        return [()] if e == 0 else []
    if e < n * lo or e > n * hi:
        return []
    return [(d,) + r for d in range(hi, lo - 1, -1) for r in size_types(n - 1, e - d, lo, d)]


def local_ok(M, N, r2, c2, s):
    """Lemma 4(a),(b): ball bounds for the children of the root and for the rows of the root"""
    k0, w0 = len(s), wt(s)
    for i, t in enumerate(s):
        inner = sum(k - 1 for k in t)
        for k in set(t):
            w = (k0 - 1) + (inner - (k - 1)) + 4 * (k - 1) - 2 * r2 - c2
            if w > min(M - k, w0 if k >= k0 else w0 - 1):
                return False
        if len(t) + 1 + sum(len(u) for u in s) - len(t) + 2 * inner - r2 > N:
            return False
    return True


def shape_base(M, N, E, r2, c2, s):
    """None if the shape is impossible, else the part of the bound of Lemma 4(c) not depending on SIZES"""
    if not local_ok(M, N, r2, c2, s):
        return None
    kc, k0 = max_degree(M, r2, c2), len(s)
    kids = [k for t in s for k in t]
    exact = sum(len(t) * (k0 - 1 + sum(k - 1 for k in t)) for t in s)      # incidences of the root rows
    rest = E - k0 - len(kids)                                             # incidences of the other rows
    spare = r2 - sum(len(t) == 1 for t in s)
    opts = [2 * (2 * z + convex_min(rest - 2 * z, M - k0 - z)) - 2 * z * (kc - 3)
            for z in range(spare + 1) if M - k0 - z > 0 and rest - 2 * z >= 3 * (M - k0 - z)]
    return exact + min(opts) + 2 * sum((k - 1) ** 2 for k in kids) - 4 * rest if opts else None


def sum_bounds(M, N, r2, c2, s, base, q):
    """Lemma 4(c): (lower bound, upper bound) for the sum of all w(c)"""
    kr, k0, w0 = max_degree(N, c2, r2), len(s), wt(s)
    kids = [k for t in s for k in t]
    z2 = kids.count(2) + q.count(2) + (k0 == 2)
    lower = base + 2 * sum(k * (k - 1) for k in q) - 2 * z2 * (kr - 3)
    upper = w0 + sum(min(M - k, w0 if k >= k0 else w0 - 1) for k in kids + list(q))
    return lower, upper


def sizes_ok(M, N, r2, c2, s, base, q):
    lower, upper = sum_bounds(M, N, r2, c2, s, base, q)
    return sum(t.count(2) for t in s) + q.count(2) + (len(s) == 2) <= c2 and lower <= upper


def cases(M, N, E, r2=0, c2=0):
    out = []
    for s in shapes(M, N, r2, c2):
        base = shape_base(M, N, E, r2, c2, s)
        if base is not None:
            used = len(s) + sum(map(sum, s))
            for q in size_types(N - 1 - sum(map(len, s)), E - used, 2 if c2 else 3, max_degree(M, r2, c2)):
                if sizes_ok(M, N, r2, c2, s, base, q):
                    out.append((s, q))
    return out


if __name__ == '__main__':
    a = list(map(int, sys.argv[1:])) + [0, 0]
    L = cases(*a[:5])
    print(a[:5], 'max sizes', max_degree(a[0], a[3], a[4]), max_degree(a[1], a[4], a[3]), 'shapes', len({s for s, _ in L}), 'cases', len(L), file=sys.stderr)
    for s, q in L:
        print(show(s), ''.join(map(str, q)) or '-')
