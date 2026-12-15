"""Exact active-constraint enumeration for the weighted hyperstars (Python 3)."""
import json
from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import comb, gcd
from pathlib import Path


def determinant(matrix):
    """Fraction-free elimination; all input coefficients are integers."""
    if not matrix:
        return 1
    work = [list(row) for row in matrix]
    denominator, sign = 1, 1
    for j in range(len(work)-1):
        pivot_row = next((i for i in range(j, len(work)) if work[i][j]), None)
        if pivot_row is None:
            return 0
        if pivot_row != j:
            work[j], work[pivot_row] = work[pivot_row], work[j]
            sign = -sign
        pivot = work[j][j]
        for i in range(j+1, len(work)):
            for k in range(j+1, len(work)):
                work[i][k] = (pivot*work[i][k]-work[i][j]*work[j][k])//denominator
        denominator = pivot
    return sign*work[-1][-1]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def rays(m, hubs, weights, orbit):
    leaves = m-hubs
    a, b, *hub_weights = weights
    scores = [[a]+[0]*(leaves-1)+[b]*hubs]
    for j, weight in enumerate(hub_weights, 1):
        scores.append([0]*leaves+[weight]*j+[0]*(hubs-j))
    winner = scores[orbit]
    rivals = scores[:orbit]+scores[orbit+1:]
    for index in (leaves-1, m-1):
        half = [100]*m
        half[index] = -100
        rivals.append(half)
    prefixes = [list(range(0, i+1)) for i in range(leaves)]
    prefixes += [list(range(leaves, i+1)) for i in range(leaves, m)]
    cuts = [[sum(winner[i]-rival[i] for i in prefix) for prefix in prefixes]
            for rival in rivals]
    result = set()
    for size in range(1, len(cuts)+2):
        for support in combinations(range(m), size):
            rows = [[cut[i] for i in support] for cut in cuts]
            for active in combinations(rows, size-1):
                # Cofactors span the one-dimensional kernel of a full-rank minor.
                kernel = [(-1)**j * determinant([r[:j]+r[j+1:] for r in active])
                          for j in range(size)]
                if kernel[0] < 0:
                    kernel = [-u for u in kernel]
                if min(kernel) <= 0 or any(dot(r, kernel)<0 for r in rows):
                    continue
                divisor = reduce(gcd, kernel)
                point = [0]*m
                for j, value in zip(support, kernel):
                    for i in prefixes[j]:
                        point[i] += value//divisor
                result.add(tuple(point))
    assert result
    return result


def certify(case):
    m, hubs = case['m'], case['k']
    leaves = m-hubs
    mu = Fraction(case['mu'])
    a, b, *cs = [Fraction(w) for w in (case['a'], case['b'], *case['c'])]
    weights = [100*x for x in (a, b, *cs)]
    assert len(cs)==hubs and all(x.denominator==1 and x>0 for x in weights)
    assert a>=2 and cs[0]>=2
    ell = max((m-3-hubs*b)/(a-1), (m-3)/(cs[0]-1))
    assert 1<=ell<m-2 and max(0, (2*ell-m+2)/(ell*ell+m-1))<=mu

    matrix = case['E']
    assert len(matrix)==5 and all(len(row)==5 for row in matrix)
    assert all(matrix[i][j]==matrix[j][i] for i in range(5) for j in range(5))
    scale = 10**8
    for sign in [-1, 1]:
        test = [[int(i==j)*mu.numerator*scale+sign*v*mu.denominator
                 for j,v in enumerate(row)] for i,row in enumerate(matrix)]
        assert all(determinant([row[:s] for row in test[:s]])>0 for s in range(1,6))

    sizes = []
    for j in range(hubs+1):
        points = rays(m, hubs, list(map(int, weights)), j)
        sizes.append(len(points))
        for x in points:
            if j==0:
                linear = [scale*x[0], *[-scale*u for u in x[1:leaves]],
                          *[scale*u for u in reversed(x[leaves:])]]
                positions = [0, 1, 2, leaves, leaves+1]
                for idx, row in zip(positions, matrix):
                    linear[idx] += dot(row, [x[k] for k in positions])
            else:
                negative = [-t for t in x]
                negative[leaves:leaves+j] = reversed(x[leaves:leaves+j])
                linear = [mu.denominator*u+mu.numerator*v for u,v in zip(negative,x)]
            assert min(dot(linear,y) for y in points)>=0, (m,j,x)

    assert all((n-1)*(1+(n+1)*mu)**2 < 2*n for n in range(m+1, 15))
    sites = 2**(m-1) + leaves*2**(hubs+1) + sum(comb(hubs,j)*2**j for j in range(1,hubs+1))
    print(f'm={m}, sites={sites}, tolerance={mu}, ray counts={sizes}')


if __name__ == '__main__':
    for case in json.loads(Path(__file__).with_name('hyperstar-data.json').read_text()):
        certify(case)
