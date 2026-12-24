"""Check a necessary condition for ordinary border rank at most fourteen."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import product
from pathlib import Path
import os
import shlex
import subprocess
import tempfile

from nine import F, G, V, W

P = 103
A = tuple(product(V, repeat=2))
CANDIDATES = (
    ((0,), (11,), (33,), (12, 21), (36, 63)),
    ((0,), (11,), (13, 31), (16, 61), (15, 36, 51, 63)),
)


def run_support():
    folder = Path(__file__).resolve().parent
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "support"
        subprocess.run(compiler + ["-O3", "-std=c++17", str(folder / "support.cpp"),
                                   "-o", str(exe)], check=True)
        text = subprocess.check_output([str(exe)], text=True)
        assert "13991544 pivot choices" in text and "Two spaces remain." in text
        print(text.strip(), flush=True)


def accumulate(z, v, factor):
    for k, x in v.items():
        a = (z.get(k, 0)+x*factor) % P
        if a:
            z[k] = a
        else:
            z.pop(k, None)


def scaled(v, a):
    return {k: a*x % P for k, x in v.items() if (a*x) % P}


def reduce_columns(cols):
    """Reduce a column and the same combination of source coordinates."""
    pivots, relations = {}, []
    for i, col in enumerate(cols):
        z, r = scaled(col, 1), {i: 1}
        while z:
            p = min(z)
            if p not in pivots:
                c = pow(z[p], -1, P)
                pivots[p] = (scaled(z, c), scaled(r, c))
                break
            v, w = pivots[p]
            a = -z[p]
            accumulate(z, v, a)
            accumulate(r, w, a)
        else:
            relations.append(r)
    return pivots, relations


def remainder(col, pivots):
    z = scaled(col, 1)
    for p in sorted(pivots):
        if p in z:
            accumulate(z, pivots[p][0], -z[p])
    return z


def cuts(f):
    return [{(i, j): f[tuple(sorted((i, j, k)))] for i, j in A
             if tuple(sorted((i, j, k))) in f} for k in V]


def column(e, a):
    return {(min(a, i), max(a, i), j): x*(1 if a < i else -1)
            for (i, j), x in e.items() if i != a}


def wt(pair):
    return sum(W[i] for i in pair)


def variation(k, j, perturb=True):
    extra = [{divmod(x, 10): 1 for x in row} for row in CANDIDATES[k]]
    lines = cuts(F)+extra
    basis, r = reduce_columns(lines)
    assert len(basis) == 14 and not r
    free = [x for x in A if x not in basis]
    space, relations = reduce_columns(column(e, a) for e, a in product(lines, V))
    assert len(space) == 112 and len(relations) == 14

    def equations(change):
        z = {}
        for l, rel in enumerate(relations):
            terms = {}
            for h, coeff in rel.items():
                i, a = divmod(h, 9)
                if i in change:
                    accumulate(terms, column(change[i], a), coeff)
            for y, t in remainder(terms, space).items():
                z[l, y] = t
        return z

    unknowns = []
    for i, e in enumerate(extra, 9):
        d, = {wt(x) for x in e}
        for x in free:
            if wt(x) == d+j:
                unknowns.append(equations({i: {x: 1}}))
    fixed = dict(enumerate(cuts(G))) if j == 2 and perturb else {}
    return (len(unknowns), len(reduce_columns(unknowns)[0]),
            len(reduce_columns(unknowns+[equations(fixed)])[0]))


def verify():
    assert all(sum(W[i] for i in m) == 0 for m in F)
    assert list(G.items()) == [((2, 5, 5), 1)] and sum(W[i] for i in (2, 5, 5)) == 2
    run_support()
    for k, second in enumerate((8, 9)):
        assert variation(k, 1) == (10, 10, 10)
        assert variation(k, 2) == (second, second, second+1)
        assert variation(k, 2, False) == (second, second, second)
    print("Characteristic 103. The two ordinary second-order systems have ranks 8 and 9, augmented ranks 9 and 10.")


if __name__ == "__main__":
    verify()
