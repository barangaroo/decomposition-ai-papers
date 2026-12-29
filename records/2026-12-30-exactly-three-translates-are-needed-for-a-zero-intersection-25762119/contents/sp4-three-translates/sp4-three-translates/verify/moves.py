"""Binary coefficient certificates for one fixed list, applied to every starting label."""
import argparse
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import json
import sys

if not __debug__:
    sys.exit("Run without -O.")

I = ((1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1))
G = ((0,0,0,-1), (1,0,0,0), (0,1,0,0), (0,0,1,0))
H = ((1,1,0,1), (0,1,0,1), (0,0,1,0), (0,0,-1,1))
K = ((0,1,-1,-1), (0,0,1,0), (0,0,1,1), (-1,1,0,0))
J = ((0,0,1,0), (0,0,0,1), (-1,0,0,0), (0,-1,0,0))


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True)) for col in zip(*b))
                 for row in a)


def wedge(m):
    # The missing coordinate p24 is -p13 on the primitive subspace.
    pairs = [(0,1), (2,3), (0,3), (1,2), (0,2), (1,3)]
    def coordinate(i, j):
        c = [m[i][r]*m[j][s]-m[i][s]*m[j][r] for r, s in pairs]
        return tuple(c[:4]+[c[4]-c[5]])
    w = tuple(coordinate(i, j) for i, j in pairs)
    assert all(a == -b for a, b in zip(w[-1], w[-2], strict=True))
    return w[:5]


def times(f, g):
    product = set()
    for x in f:
        for y in g:
            product.symmetric_difference_update([tuple(sorted(x+y))])
    return product


def candidates(mats, order, degree, quadric):
    n = len(mats[0])
    if quadric:
        for mon in combinations_with_replacement(range(n), degree-2):
            yield times({(0,1), (2,3), (4,4)}, {mon})
    columns = [[{(i,) for i, a in enumerate(row) if a % 2} for row in m] for m in mats]
    for cs in combinations(columns, order):
        for rs in combinations(range(n), order):
            minor = set()
            for perm in permutations(rs):
                term = {()}
                for col, r in zip(cs, perm, strict=True):
                    term = times(term, col[r])
                minor ^= term  # Permutation signs coincide modulo two.
            for mon in combinations_with_replacement(range(n), degree-order):
                yield times(minor, {mon})


def cover(mats, order, degree, quadric=False):
    columns = list(combinations_with_replacement(range(len(mats[0])), degree))
    pivots, selected = {}, []
    size = 0
    for index, f in enumerate(candidates(mats, order, degree, quadric)):
        size += 1
        while f:
            key = min(f)
            if key not in pivots:
                pivots[key] = f
                selected.append(index)
                break
            f ^= pivots[key]
    assert set(pivots) == set(columns), (len(pivots), len(columns))
    return {"shape": [size, len(columns)], "rows_zero_based": selected}


def certificates(mutate=False):
    mats = [I, G, H, K]
    for t in mats:
        assert mul(mul(tuple(zip(*t)), J), t) == J
    assert mul(mul(H, G), K) == I
    if mutate:
        mats[-1] = G
    return {"standard": cover(mats, 3, 5), "primitive": cover([wedge(t) for t in mats], 3, 3, True)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.base:
        base = cover([((1,0),(0,1)), ((1,1),(0,1)), ((1,0),(1,1))], 2, 2)
        assert base == {"shape": [3,3], "rows_zero_based": [0,1,2]}
        print("Binary quadratic control has rank three")
    else:
        result = certificates(args.mutate)
        saved = json.loads(Path(__file__).with_name("moves_certificate.json").read_text())
        assert result == saved
        print("Full coefficient ranks modulo two:", *(v["shape"] for v in result.values()))
