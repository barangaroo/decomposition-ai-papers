"""Exact check of the constant-dimension step for an operator with an eigenform.

Setting (Section "Six variables at ordinary border rank eight", cubic minimal
polynomial, eigenform case).  V = C^6 is a direct sum of cyclic C[t]-modules
(Jordan chains) for an operator M with minimal polynomial of degree three.
One chain M_0 of length m with eigenvalue lam is marked; the functional ell is
evaluation at lam on M_0 and zero on all other chains.  We compute the dimension
of the space of symmetric trilinear forms T with

    T(h, M v, w) = T(h, v, M w)   for all h in ker(ell), v, w in V        (1)

(a) for the Jordan operator itself, and (b) for a deformed operator in which
every chain polynomial (t-lam)^k is replaced by a product of the first k roots
of a fixed list of distinct roots, with lam in position m of its list, and we
compare both with the closed formula

    sum over eigenspaces E of the deformed operator of dim Sym^3 E
      + (6 - dim of the marked eigenspace).

All linear algebra is exact over Q (fractions.Fraction).  Every comparison is an
assertion; the script exits with a non-zero status if any assertion fails.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys
import time
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb

EIGENVALUES = (-3, 2, 7)       # distinct eigenvalues used for the primary parts
OFFSETS = (0, 11, 23)          # root list lam + OFFSETS[j] (all values distinct)


def partitions(n, largest=None):
    if largest is None:
        largest = n
    if n == 0:
        yield ()
        return
    for part in range(min(n, largest), 0, -1):
        for tail in partitions(n - part, part):
            yield (part,) + tail


def compositions(n, parts):
    if parts == 1:
        yield (n,)
        return
    for head in range(1, n - parts + 2):
        for tail in compositions(n - head, parts - 1):
            yield (head,) + tail


def rank(rows, ncols):
    """Exact rank over Q by Gaussian elimination."""
    rows = [list(map(Fraction, r)) for r in rows if any(r)]
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        p = rows[r][c]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c] / p
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def chain_block(length, shifts):
    """Matrix of multiplication by u = t - lam on C[u]/(prod (u - s) for s in shifts)
    in the basis 1, u, ..., u^(length-1).  Returns (length x length) list, column j
    = image of u^j."""
    p = [1]
    for s in shifts:
        p = poly_mul(p, [-s, 1])          # coefficients low -> high, monic
    mat = [[0] * length for _ in range(length)]
    for j in range(length - 1):
        mat[j + 1][j] = 1
    # u * u^(length-1) = u^length = -(lower coefficients of p)
    for i in range(length):
        mat[i][length - 1] = -p[i]
    return mat


def build_operator(primary, marked, deformed):
    """Return (M as 6x6 list, ell as list of 6) in the chain basis.

    primary: tuple of partitions, one per eigenvalue.
    marked:  (group index, chain index) of the marked chain.
    """
    n = 6
    M = [[0] * n for _ in range(n)]
    ell = [0] * n
    pos = 0
    used_values = set()
    for g, chains in enumerate(primary):
        lam = EIGENVALUES[g]
        mlen = chains[marked[1]] if g == marked[0] else None
        # root list for this eigenvalue (as shifts u-roots, i.e. root - lam)
        if g == marked[0]:
            others = [o for o in OFFSETS if o != 0]
            roots = []
            k = 0
            for p in range(3):
                if p == mlen - 1:
                    roots.append(0)        # lam itself in position m
                else:
                    roots.append(others[k] if k < len(others) else 31 + k)
                    k += 1
        else:
            roots = list(OFFSETS)
        if deformed:
            # the deformed operator must have distinct roots: the roots used in this primary part are
            # distinct, and no root value is shared with another primary part
            used = roots[:max(chains)]
            assert len(set(used)) == len(used), ("repeated root", primary, marked, used)
            vals = {lam + r for r in used}
            assert not (vals & used_values), ("root shared between primary parts", primary, marked)
            used_values |= vals
        for c, length in enumerate(chains):
            shifts = roots[:length] if deformed else [0] * length
            blk = chain_block(length, shifts)
            for i in range(length):
                for j in range(length):
                    M[pos + i][pos + j] = blk[i][j] + (lam if i == j else 0)
            if (g, c) == marked:
                ell[pos] = 1               # evaluation at u = 0 is the coefficient of 1
            pos += 1 * length
    assert pos == n
    return M, ell


def balance_dimension(M, ell):
    n = 6
    triples = list(combinations_with_replacement(range(n), 3))
    col = {t: i for i, t in enumerate(triples)}

    def idx(a, b, c):
        return col[tuple(sorted((a, b, c)))]

    # basis of ker(ell)
    piv = next(i for i in range(n) if ell[i] != 0)
    kernel = []
    for i in range(n):
        if i == piv:
            continue
        v = [Fraction(0)] * n
        v[i] = Fraction(1)
        v[piv] = Fraction(-ell[i], ell[piv])
        kernel.append(v)
    rows = []
    for h in kernel:
        for vi in range(n):
            for wi in range(n):
                row = [Fraction(0)] * len(triples)
                # T(h, M e_vi, e_wi) - T(h, e_vi, M e_wi)
                for a in range(n):
                    if h[a] == 0:
                        continue
                    for b in range(n):
                        if M[b][vi]:
                            row[idx(a, b, wi)] += h[a] * M[b][vi]
                        if M[b][wi]:
                            row[idx(a, vi, b)] -= h[a] * M[b][wi]
                rows.append(row)
    return len(triples) - rank(rows, len(triples))


def formula(primary, marked):
    split = []
    marked_dim = None
    for g, chains in enumerate(primary):
        for p in range(max(chains)):
            d = sum(1 for k in chains if k > p)
            split.append(d)
        if g == marked[0]:
            m = chains[marked[1]]
            marked_dim = sum(1 for k in chains if k >= m)
    return sum(comb(d + 2, 3) for d in split) + 6 - marked_dim


def main():
    start = time.time()
    count = 0
    seen = {}
    for distinct in range(1, 4):
        for sizes in compositions(6, distinct):
            for primary in product(*(partitions(s) for s in sizes)):
                if sum(max(ch) for ch in primary) != 3:
                    continue
                for g, chains in enumerate(primary):
                    for length in sorted(set(chains)):
                        marked = (g, chains.index(length))
                        M0, ell0 = build_operator(primary, marked, deformed=False)
                        M1, ell1 = build_operator(primary, marked, deformed=True)
                        d0 = balance_dimension(M0, ell0)
                        d1 = balance_dimension(M1, ell1)
                        df = formula(primary, marked)
                        assert d0 == d1 == df, (primary, marked, d0, d1, df)
                        count += 1
                        seen[df] = seen.get(df, 0) + 1
    assert count == 68, count
    print("configurations checked:", count)
    print("(dimension, count):", sorted(seen.items()))
    print("deformed operators have distinct roots in every case")
    print("special dimension = deformed dimension = formula in every case")
    print("ALL ASSERTIONS HOLD (%.2f s)" % (time.time() - start))


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print("ASSERTION FAILED:", exc)
        sys.exit(1)
