"""Direct simplicial nerve computation. Integer elimination over Q."""
if not __debug__:
    raise SystemExit('Verification requires assertions')
from fractions import Fraction as F
from itertools import combinations, product
import json
import math
from pathlib import Path

here = Path(__file__).resolve().parent
vals = json.loads((here.parent/'values.json').read_text())
geom = json.loads((here/'boxes.json').read_text())


def rank(columns):
    basis = {}
    for col in columns:
        while col:
            i = min(col)
            if i not in basis:
                basis[i] = col
                break
            b = basis[i]
            c = col[i]
            common = math.gcd(c, b[i])
            t, u = b[i] // common, c // common
            nxt = {}
            for j in col.keys() | b.keys():
                v = col.get(j, 0)*t-b.get(j, 0)*u
                if v:
                    nxt[j] = v
            col = nxt
    return len(basis)


def simplex_ranks(bricks):
    # Closed intervals in each coordinate. Count all intersections from scratch.
    counts, ranks = [], [0]
    for size in range(1, len(bricks)+2):
        matrices = []
        for ix in combinations(range(len(bricks)), size):
            if all(max(bricks[i][0][j] for i in ix) <= min(bricks[i][1][j] for i in ix)
                   for j in range(3)):
                if size == 1:
                    matrices.append({})
                else:
                    matrices.append({ix[:i]+ix[i+1:]: (-1)**i for i in range(size)})
        counts.append(len(matrices))
        ranks.append(rank(matrices))
        if not matrices:
            break
    b = [n-ranks[i+1]-ranks[i+2] for i, n in enumerate(counts[:-1])]
    assert all(x >= 0 for x in b)
    assert not any(b[3:])
    return tuple((b+[0, 0, 0])[:3])


def scores(u, v, occupied, sheets=0, desc=geom):
    # Recombine the sides and the base into just one convex grain.
    x1, y1, x2, y2 = desc['base']
    if u:
        x1 = desc['left'][0]
    if v:
        x2 = desc['right'][2]
    rects = [[x1, y1, x2, y2]]+[r for r, t in zip(desc['probes'], occupied) if t]
    bricks = [((a,b,0), (c,d, max(sheets-1, 0))) for a,b,c,d in rects]
    xmin, ymin, xmax, ymax = (op(r[j] for r in rects) for j, op in enumerate([min,min,max,max]))
    bricks += [((xmin,ymin,t), (xmax,ymax,t)) for t in range(sheets)]
    return simplex_ranks(bricks)


def main():
    averages = [[F(),F()] for _ in range(2)]
    cases = 0
    for u, v, a, b, c in product([0,1], repeat=5):
        result = scores(u, v, (a,b,c))
        for i in (0,1):
            averages[u ^ v][i] += F(result[i], 16)
        for m in range(1, int(vals['PLANES'])+1):
            assert scores(u,v,(a,b,c),m) == (1, (m-1)*(result[0]-1), (m-1)*result[1])
        cases += 1
    assert all(a-b == F(vals['GAP']) for a, b in zip(*averages))
    assert cases == int(vals['CATEGORIES'])
    print('independent nerves with rational ranks', cases, 'mean ranks', averages)
    # Instead of histograms, pair every mask with odd parity by flipping one hidden bit.
    for length in range(2,int(vals['MAXBITS'])+1):
        for visible in product(range(2),repeat=length):
            if all(visible):
                continue
            j = visible.index(0)
            for original in product(range(2),repeat=length):
                if sum(original)%2:
                    continue
                other = original[:j]+(1-original[j],)+original[j+1:]
                assert sum(other)%2
                assert all(not see or x == y for see,x,y in zip(visible,original,other))
    print('involutions through', vals['MAXBITS'], 'bits')


if __name__ == '__main__':
    main()
