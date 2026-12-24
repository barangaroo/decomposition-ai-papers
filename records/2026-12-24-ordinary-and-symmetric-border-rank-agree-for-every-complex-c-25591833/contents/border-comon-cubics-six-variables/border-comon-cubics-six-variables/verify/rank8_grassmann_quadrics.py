"""Two exact linear-algebra facts used in Section "Six variables at ordinary
border rank eight".

 1. Quadrics on the 10-dimensional space Lambda^2 C^5 that vanish on all
    decomposable bivectors x ^ y form a space of dimension at most 5 (hence
    exactly the span of the five Pluecker quadrics, which vanish there and are
    linearly independent).  We evaluate the 55 quadratic monomials in the
    Pluecker coordinates at 90 integer decomposable bivectors and check that the
    evaluation matrix has rank 50 over Q.
 2. Dominance for a binary pencil on three fixed forms: in four variables
    u_1..u_4, the spaces u_k^2 * V^* (k = 1..4) together with
    (u_1+u_2+u_3+u_4)^2 * V^* span all 20 quaternary cubics.

Exact rational arithmetic; assertions; non-zero exit status on failure.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys
import time
from fractions import Fraction
from itertools import combinations, combinations_with_replacement


def rank(rows):
    rows = [[Fraction(v) for v in r] for r in rows if any(r)]
    if not rows:
        return 0
    ncols = len(rows[0])
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c] / rows[r][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def check_grassmann():
    pairs = list(combinations(range(5), 2))
    monos = list(combinations_with_replacement(range(len(pairs)), 2))
    assert len(monos) == 55
    rows = []
    seed = 12345
    for _ in range(90):
        vec = []
        for _ in range(10):
            seed = (1103515245 * seed + 12345) % (2 ** 31)
            vec.append(seed % 11 - 5)
        x, y = vec[:5], vec[5:]
        p = [x[i] * y[j] - x[j] * y[i] for (i, j) in pairs]
        rows.append([p[a] * p[b] for (a, b) in monos])
    r = rank(rows)
    assert r == 50, r
    # the five Pluecker quadrics vanish on these points and are independent
    def pl(i, j):
        return pairs.index((i, j))
    pluecker = []
    for omit in range(5):
        a, b, c, d = [k for k in range(5) if k != omit]
        q = [0] * 55
        for (s, (i1, j1), (i2, j2)) in ((1, (a, b), (c, d)), (-1, (a, c), (b, d)),
                                       (1, (a, d), (b, c))):
            key = tuple(sorted((pl(i1, j1), pl(i2, j2))))
            q[monos.index(key)] += s
        pluecker.append(q)
    for row in rows:
        for q in pluecker:
            assert sum(Fraction(u) * v for u, v in zip(row, q)) == 0
    assert rank(pluecker) == 5
    print("quadrics vanishing on decomposable bivectors in Lambda^2 C^5: dimension 5")


def check_quaternary():
    monos = list(combinations_with_replacement(range(4), 3))
    col = {m: i for i, m in enumerate(monos)}

    def times_square_linear(square_form, lin):
        # coefficients of (square_form)^2 * lin in the monomial basis
        sq = {}
        for i in range(4):
            for j in range(4):
                if square_form[i] and square_form[j]:
                    key = tuple(sorted((i, j)))
                    sq[key] = sq.get(key, 0) + square_form[i] * square_form[j]
        row = [0] * len(monos)
        for (i, j), c in sq.items():
            for k in range(4):
                if lin[k]:
                    row[col[tuple(sorted((i, j, k)))]] += c * lin[k]
        return row

    unit = [[1 if i == k else 0 for i in range(4)] for k in range(4)]
    rows = []
    for k in range(4):
        for lin in unit:
            rows.append(times_square_linear(unit[k], lin))
    for lin in unit:
        rows.append(times_square_linear([1, 1, 1, 1], lin))
    r = rank(rows)
    assert r == 20, r
    print("u_k^2 V* (k=1..4) and (u_1+..+u_4)^2 V* span all 20 quaternary cubics")


def main():
    start = time.time()
    check_grassmann()
    check_quaternary()
    print("ALL ASSERTIONS HOLD (%.2f s)" % (time.time() - start))


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print("ASSERTION FAILED:", exc)
        sys.exit(1)
