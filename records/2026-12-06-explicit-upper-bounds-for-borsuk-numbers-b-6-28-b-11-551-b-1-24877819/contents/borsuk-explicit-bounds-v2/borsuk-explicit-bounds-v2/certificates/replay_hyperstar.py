"""Independent integer double-description replay for the ordered hyperstar chambers."""
from fractions import Fraction as F
from functools import reduce
from math import gcd, lcm


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def primitive(vector):
    divisor = reduce(gcd, vector)
    return tuple(i // divisor for i in vector)


def cut(rays, row, facet, dimension):
    """Intersect a pointed cone with one halfspace, keeping its extreme rays."""
    neg, pos, keep = [], [], {}
    for ray, incidence in rays.items():
        slack = dot(ray, row)
        if slack < 0:
            neg.append((ray, incidence, slack))
        elif slack > 0:
            pos.append((ray, incidence, slack))
            keep[ray] = incidence
        else:
            keep[ray] = incidence | facet
    for x, ix, sx in neg:
        for y, iy, sy in pos:
            common = ix & iy
            # An edge spans a two-dimensional face. Its common tight rows
            # have rank d-2, so their number must be at least d-2.
            if bin(common).count('1') < dimension - 2:
                continue
            # The minimal common face is the intersection of the common
            # tight facets. For a two-face its only extreme rays are x,y.
            if any(inc & common == common for z, inc in rays.items()
                   if z != x and z != y):
                continue
            crossing = primitive(tuple(sy*t-sx*u for t, u in zip(x, y)))
            keep[crossing] = common | facet
    return keep


def ordered_extremes(m, k, a, b, cs, j):
    leaves = m-k
    # The two ordered blocks each have prefix indicators as extreme rays.
    # A prefix of length r has only the r-th successive difference nonzero.
    rays = {}
    full = (1 << m) - 1
    for start, size in ((0, leaves), (leaves, k)):
        for r in range(1, size+1):
            index = start+r-1
            ray = tuple(int(start <= i <= index) for i in range(m))
            rays[ray] = full ^ (1 << index)

    scores = [(a,) + (0,)*(leaves-1) + (b,)*k]
    scores.extend((0,)*leaves+(c,)*s+(0,)*(k-s)
                  for s, c in enumerate(cs, 1))
    target = scores[j]
    # The even sign vectors have support at least sum|x|-2 min|x|.
    # The minimum absolute coordinate lies at the end of one ordered block.
    rivals = scores[:j]+scores[j+1:]
    rivals += [tuple(-1 if i == t else 1 for i in range(m))
               for t in (leaves-1, m-1)]
    for index, rival in enumerate(rivals):
        row = [s-t for s,t in zip(target, rival)]
        den = lcm(*(F(v).denominator for v in row))
        row = tuple(int(den*v) for v in row)
        rays = cut(rays, row, 1 << (m+index), m)
    assert rays
    return sorted(rays)


def halfcube_bound(m, k, a, b, cs):
    # Scaling a negative coordinate to -1 makes every other coordinate >=1.
    # A cross-coordinate B at a leaf is supported by one hyperstar of score
    # a B+b k. At a hub its singleton competitor has score cs[0] B.
    assert a >= 2 and cs[0] >= 2
    ell = max((m-3-b*k)/(a-1), F(m-3)/(cs[0]-1))
    assert 1 <= ell < m-2
    return max(0, (2*ell-(m-2))/(ell*ell+m-1))


def adverse(ray, k, j):
    leaves = len(ray)-k
    if j == 0:
        return (ray[0],) + tuple(-x for x in ray[1:leaves]) + ray[leaves:][::-1]
    return (tuple(-x for x in ray[:leaves]) + ray[leaves:leaves+j][::-1]
            + tuple(-x for x in ray[leaves+j:]))


MATRIX_DENOMINATOR = 10**8


def check_spectral_bound(matrix, cap):
    scale = MATRIX_DENOMINATOR
    size = len(matrix)
    assert size == 5 and all(len(row) == size for row in matrix)
    assert all(matrix[i][j] == matrix[j][i] for j in range(size) for i in range(size))
    for sign in (1, -1):
        # Positive-definite Schur complements prove both inequalities.
        form = [[cap*scale*(i == j)+sign*matrix[i][j] for j in range(size)]
                for i in range(size)]
        while form:
            pivot = form[0][0]
            assert pivot > 0
            form = [[form[i][j]-form[i][0]*form[0][j]/pivot for j in range(1,len(form))]
                    for i in range(1,len(form))]


def replay(data):
    m, k = data['m'], data['k']
    a, b, mu = (F(data[name]) for name in ('a','b','mu'))
    cs = [F(c) for c in data['c']]
    assert len(cs) == k and all(c > 0 for c in (a,b,*cs))
    assert halfcube_bound(m,k,a,b,cs) <= mu
    for n in range(m+1, 15):
        assert (n-1)*(1+(n+1)*mu)**2 < 2*n
    matrix = data['E']
    check_spectral_bound(matrix, mu)
    slots = (0,1,2,m-k,m-k+1)
    counts = []
    for j in range(k+1):
        rays = ordered_extremes(m,k,a,b,cs,j)
        counts.append(len(rays))
        if j == 0:
            def functional(z):
                y = [MATRIX_DENOMINATOR*entry for entry in adverse(z,k,j)]
                for i, slot in enumerate(slots):
                    y[slot] += dot(matrix[i], [z[t] for t in slots])
                return y
        else:
            def functional(z):
                return [mu.denominator*r + mu.numerator*s for r,s in zip(adverse(z,k,j),z)]
        for r in rays:
            linear = functional(r)
            assert all(dot(linear,s) >= 0 for s in rays), (m,k,j,r)
    from math import comb
    sites = 2**(m-1)+(m-k)*2**(k+1)+sum(comb(k,j)*2**j for j in range(1,k+1))
    print(f'm={m}, k={k}, sites={sites}, half-cube tolerance {halfcube_bound(m,k,a,b,cs)}, '
          f'ordered rays {counts}, tolerance {mu} PASS')


if __name__ == '__main__':
    import json
    from pathlib import Path
    for case in json.loads(Path(__file__).with_name('hyperstar-data.json').read_text()):
        replay(case)
